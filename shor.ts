/**
 * =========================================================
 *  SHOR'S ALGORITHM (STATE-VECTOR SIMULATION)
 * =========================================================
 * Факторизация на малки числа N чрез квантово order-finding,
 * симулирано класически (state vector).
 *
 * Ограничения:
 * - експоненциална памет: 2^(m+n)
 * - предназначено за малки N (примерно 15, 21, 33)
 */

import { pathToFileURL } from 'node:url';

/** Комплексно число (re + i·im) */
type Complex = { re: number; im: number };

/** Създава комплексно число. */
function complex(re = 0, im = 0): Complex {
	return { re, im };
}

/** Събира две комплексни числа. */
function cAdd(a: Complex, b: Complex): Complex {
	return { re: a.re + b.re, im: a.im + b.im };
}

/** Умножава две комплексни числа. */
function cMul(a: Complex, b: Complex): Complex {
	return { re: a.re * b.re - a.im * b.im, im: a.re * b.im + a.im * b.re };
}

/** Умножава комплексно число със скалар. */
function cScale(a: Complex, s: number): Complex {
	return { re: a.re * s, im: a.im * s };
}

/** Връща квадрат на модула |a|². */
function cAbs2(a: Complex): number {
	return a.re * a.re + a.im * a.im;
}

/**
 * Връща елемент от масив по индекс или хвърля грешка.
 */
function at<T>(arr: readonly T[], i: number, msg = 'Index out of bounds'): T {
	const v = arr[i];
	if (v === undefined) throw new Error(`${msg}: ${i}`);
	return v;
}

/**
 * Задава елемент в масив по индекс или хвърля грешка.
 */
function setAt<T>(arr: T[], i: number, value: T, msg = 'Index out of bounds'): void {
	if (arr[i] === undefined) throw new Error(`${msg}: ${i}`);
	arr[i] = value;
}

/**
 * НОД (GCD) чрез алгоритъма на Евклид.
 * @param a Първо число
 * @param b Второ число
 * @returns gcd(a, b)
 */
function gcd(a: bigint, b: bigint): bigint {
	while (b !== 0n) {
		const t = a % b;
		a = b;
		b = t;
	}
	return a < 0n ? -a : a;
}

/**
 * Бързо степенуване по модул: base^exp mod mod.
 * @param base Основа
 * @param exp Експонента
 * @param mod Модул
 */
function modPow(base: bigint, exp: bigint, mod: bigint): bigint {
	let res = 1n;
	let b = base % mod;
	let e = exp;
	while (e > 0n) {
		if (e & 1n) res = (res * b) % mod;
		b = (b * b) % mod;
		e >>= 1n;
	}
	return res;
}

/** Проверява дали n е четно. */
function isEven(n: bigint): boolean {
	return (n & 1n) === 0n;
}

/**
 * Битова дължина на bigint (колко бита са нужни да го представим).
 */
function bitLength(n: bigint): number {
	let x = n;
	let bits = 0;
	while (x > 0n) {
		x >>= 1n;
		bits++;
	}
	return Math.max(bits, 1);
}

/**
 * Връща произволно цяло число в [0, max).
 */
function randInt(max: number): number {
	return Math.floor(Math.random() * max);
}

/**
 * Приближава реално число x с рационално p/q чрез верижни дроби, q ≤ maxDen.
 * Използва се за извличане на периода r от измерване s/Q.
 */
function continuedFraction(x: number, maxDen: number): { num: number; den: number } {
	let a0 = Math.floor(x);
	let p0 = 1,
		q0 = 0;
	let p1 = a0,
		q1 = 1;

	let frac = x - a0;

	while (Math.abs(x - p1 / q1) > 1e-12 && q1 < maxDen && frac !== 0) {
		frac = 1 / frac;
		const a = Math.floor(frac);
		const p2 = a * p1 + p0;
		const q2 = a * q1 + q0;

		p0 = p1;
		q0 = q1;
		p1 = p2;
		q1 = q2;
		frac = frac - a;
	}

	if (q1 > maxDen) return { num: p0, den: q0 };
	return { num: p1, den: q1 };
}

/**
 * Квантово състояние (state vector) за n кубита:
 * amp има дължина 2^n и съдържа комплексни амплитуди.
 */
class QuantumState {
	n: number;
	amp: Complex[];

	/**
	 * Инициализира |0...0⟩.
	 * @param nQubits брой кубити
	 */
	constructor(nQubits: number) {
		this.n = nQubits;
		const size = 1 << nQubits;
		this.amp = Array.from({ length: size }, () => complex(0, 0));
		this.amp[0] = complex(1, 0);
	}

	/**
	 * Прилага Hadamard gate върху кубит q (0 = най-ниският бит).
	 * Превръща |0⟩ -> (|0⟩+|1⟩)/√2 и |1⟩ -> (|0⟩-|1⟩)/√2 за този кубит.
	 */
	hadamard(q: number): void {
		const size = this.amp.length;
		const step = 1 << q;
		const jump = step << 1;
		const invSqrt2 = 1 / Math.sqrt(2);

		for (let base = 0; base < size; base += jump) {
			for (let i = 0; i < step; i++) {
				const i0 = base + i;
				const i1 = i0 + step;

				const a0 = at(this.amp, i0, 'hadamard amp');
				const a1 = at(this.amp, i1, 'hadamard amp');

				setAt(this.amp, i0, cScale(cAdd(a0, a1), invSqrt2), 'hadamard amp');
				setAt(this.amp, i1, cScale(cAdd(a0, cScale(a1, -1)), invSqrt2), 'hadamard amp');
			}
		}
	}

	/**
	 * Измерва първите m (най-ниските) кубита и колапсира състоянието.
	 * @returns измерената стойност (0..2^m-1)
	 */
	measureLowBits(m: number): number {
		const mask = (1 << m) - 1;
		const probs = new Array(1 << m).fill(0);

		for (let i = 0; i < this.amp.length; i++) {
			const a = at(this.amp, i, 'measure amp');
			const k = i & mask;
			probs[k] += cAbs2(a);
		}

		const r = Math.random();
		let acc = 0;
		let out = 0;
		for (let k = 0; k < probs.length; k++) {
			acc += at(probs, k, 'measure probs');
			if (r <= acc + 1e-15) {
				out = k;
				break;
			}
		}

		const p = at(probs, out, 'measure probs');
		const norm = p > 0 ? 1 / Math.sqrt(p) : 0;

		for (let i = 0; i < this.amp.length; i++) {
			const a = at(this.amp, i, 'measure amp');
			setAt(this.amp, i, (i & mask) === out ? cScale(a, norm) : complex(0, 0), 'measure amp');
		}

		return out;
	}
}

/**
 * Прилага QFT върху първите m (най-ниските) кубита.
 * Това е директна матрична версия: O(4^m). Подходящо само за малки m.
 */
function qftLowBits(state: QuantumState, m: number): void {
	const dim = 1 << m;
	const invSqrt = 1 / Math.sqrt(dim);

	for (let block = 0; block < state.amp.length; block += dim) {
		const input = state.amp.slice(block, block + dim);
		const output: Complex[] = Array.from({ length: dim }, () => complex(0, 0));

		for (let y = 0; y < dim; y++) {
			let sum = complex(0, 0);
			for (let x = 0; x < dim; x++) {
				const angle = (2 * Math.PI * x * y) / dim;
				const phase = complex(Math.cos(angle), Math.sin(angle));
				const ix = at(input, x, 'qft input');
				sum = cAdd(sum, cMul(ix, phase));
			}
			output[y] = cScale(sum, invSqrt);
		}

		for (let i = 0; i < dim; i++) {
			setAt(state.amp, block + i, at(output, i, 'qft output'), 'qft writeback');
		}
	}
}

/**
 * Oracle за модулна експонента в симулация:
 * |x⟩|y⟩ -> |x⟩|y XOR (a^x mod N)⟩
 *
 * Реално на квантов хардуер това се прави с обратими модулни умножения и ancilla.
 * Тук директно ремапваме базисните индекси (валидно за симулация).
 */
function applyModExpXorOracle(
	state: QuantumState,
	a: bigint,
	N: bigint,
	m: number,
	n: number,
): void {
	const size = state.amp.length;
	const xMask = (1 << m) - 1;
	const yMask = (1 << n) - 1;

	const newAmp: Complex[] = Array.from({ length: size }, () => complex(0, 0));

	for (let idx = 0; idx < size; idx++) {
		const amp = at(state.amp, idx, 'oracle amp');
		if (cAbs2(amp) === 0) continue;

		const x = idx & xMask;
		const y = (idx >> m) & yMask;

		const fx = Number(modPow(a, BigInt(x), N));
		const y2 = (y ^ fx) & yMask;

		const idx2 = (idx & xMask) | (y2 << m);
		newAmp[idx2] = cAdd(at(newAmp, idx2, 'newAmp'), amp);
	}

	state.amp = newAmp;
}

/**
 * Възстановява периода r от измерване s/Q чрез верижни дроби
 * и проверка дали a^r ≡ 1 (mod N).
 */
function recoverOrderFromMeasurement(s: number, Q: number, N: bigint, a: bigint): number | null {
	if (s === 0) return null;
	const x = s / Q;
	const { den } = continuedFraction(x, Number(N));

	for (let k = 1; k <= 4; k++) {
		const cand = den * k;
		if (cand > 0 && modPow(a, BigInt(cand), N) === 1n) return cand;
	}
	return null;
}

/**
 * Една квантова проба за order-finding.
 */
function quantumOrderFindOnce(N: bigint, a: bigint): number | null {
	const n = bitLength(N);
	const m = 2 * n;
	const Q = 1 << m;

	const totalQubits = m + n;
	if (totalQubits > 24) {
		throw new Error(`Too many qubits for this simulator: m=${m}, n=${n}, total=${totalQubits}`);
	}

	const st = new QuantumState(totalQubits);

	for (let q = 0; q < m; q++) st.hadamard(q);

	applyModExpXorOracle(st, a, N, m, n);

	// Частично измерване/колапс на y
	const size = st.amp.length;
	const yDim = 1 << n;
	const yProbs = new Array(yDim).fill(0);

	for (let idx = 0; idx < size; idx++) {
		const y = (idx >> m) & (yDim - 1);
		yProbs[y] += cAbs2(at(st.amp, idx, 'collapse amp'));
	}

	let rr = Math.random();
	let acc = 0;
	let yOut = 0;
	for (let y = 0; y < yDim; y++) {
		acc += at(yProbs, y, 'yProbs');
		if (rr <= acc + 1e-15) {
			yOut = y;
			break;
		}
	}

	const p = at(yProbs, yOut, 'yProbs');
	const norm = p > 0 ? 1 / Math.sqrt(p) : 0;

	for (let idx = 0; idx < size; idx++) {
		const y = (idx >> m) & (yDim - 1);
		const a0 = at(st.amp, idx, 'collapse amp');
		setAt(st.amp, idx, y === yOut ? cScale(a0, norm) : complex(0, 0), 'collapse amp');
	}

	qftLowBits(st, m);

	const s = st.measureLowBits(m);

	return recoverOrderFromMeasurement(s, Q, N, a);
}

/**
 * Извлича фактори от периода r (ако е валиден).
 */
function tryFactorFromOrder(N: bigint, a: bigint, r: number): [bigint, bigint] | null {
	if (r % 2 !== 0) return null;

	const ar2 = modPow(a, BigInt(r / 2), N);
	if (ar2 === 1n || ar2 === N - 1n) return null;

	const p = gcd(ar2 - 1n, N);
	const q = gcd(ar2 + 1n, N);

	if (p === 1n || p === N || q === 1n || q === N) return null;
	return [p, q];
}

/**
 * Факторизира N чрез Shor (симулация).
 */
export function shorFactor(
	N: bigint,
	maxTries = 25,
	opts?: { verbose?: boolean },
): [bigint, bigint] | null {
	const verbose = opts?.verbose ?? false;

	if (N <= 1n) return null;
	if (isEven(N)) return [2n, N / 2n];
	if (N <= 3n) return null;

	for (let t = 0; t < maxTries; t++) {
		const max = Number(N - 3n);
		if (!Number.isFinite(max) || max <= 0) return null;

		const aNum = 2 + randInt(max);
		const a = BigInt(aNum);

		const g = gcd(a, N);
		if (g !== 1n) {
			if (verbose) console.log(`[try ${t + 1}] a=${a} gcd(a,N)=${g} -> factors`);
			return [g, N / g];
		}

		if (verbose) console.log(`[try ${t + 1}] a=${a} (coprime)`);

		const r = quantumOrderFindOnce(N, a);
		if (r == null) {
			if (verbose) console.log(`  > no period recovered`);
			continue;
		}

		if (verbose) console.log(`  > recovered r=${r}`);

		const factors = tryFactorFromOrder(N, a, r);
		if (factors) {
			if (verbose) console.log(`  > success: ${factors[0]} * ${factors[1]}`);
			return factors;
		}

		if (verbose) console.log(`  > r not usable for factoring (try again)`);
	}

	return null;
}

/** Опции от терминала. */
type CliOptions = {
	N?: bigint; // ако липсва, не го слагаме като key изобщо
	tries: number;
	verbose: boolean;
	seed?: number; // същото
};

/** Парсва аргументи от терминала.
 * Поддържа:
 *   <N>               - числото за факторизация
 *   --tries n        - брой опити (по подразбиране 30)
 *   -v, --verbose    - подробен изход
 *   --seed n         - задава seed за PRNG (детерминирано поведение)
 */
function parseArgs(argv: string[]): CliOptions {
	let verbose = false;
	let tries = 30;
	let seed: number | undefined;
	let N: bigint | undefined;

	for (let i = 2; i < argv.length; i++) {
		const a = argv[i];
		if (a === undefined) continue;

		if (a === '-v' || a === '--verbose') {
			verbose = true;
			continue;
		}

		if (a === '--tries') {
			const v = argv[i + 1];
			if (v !== undefined) {
				const n = Number(v);
				if (Number.isFinite(n)) tries = Math.max(1, Math.trunc(n));
				i++;
			}
			continue;
		}

		if (a === '--seed') {
			const v = argv[i + 1];
			if (v !== undefined) {
				const n = Number(v);
				if (Number.isFinite(n)) seed = Math.trunc(n);
				i++;
			}
			continue;
		}

		// първият не-флаг аргумент приемаме за N
		if (!a.startsWith('-') && N === undefined) {
			N = BigInt(a);
		}
	}

	const out: CliOptions = { tries, verbose };
	if (N !== undefined) out.N = N;
	if (seed !== undefined) out.seed = seed;
	return out;
}

/**
 * Минимален детерминиран PRNG (LCG) за demo.
 * Ако подадеш --seed, замества Math.random временно.
 */
function withSeededRandom(seed: number, fn: () => void): void {
	let s = seed >>> 0;
	const old = Math.random;

	Math.random = () => {
		// LCG: Numerical Recipes
		s = (1664525 * s + 1013904223) >>> 0;
		return s / 0xffffffff;
	};

	try {
		fn();
	} finally {
		Math.random = old;
	}
}

/**
 * entry point:
 * стартира се само ако този файл е директно изпълнен.
 */
async function main() {
	const { N, tries, verbose, seed } = parseArgs(process.argv);

	if (!N) {
		console.log('Usage: npm start -- <N> [--tries n] [-v|--verbose] [--seed n]');
		console.log('Example: npm start -- 15 --tries 50 -v');
		process.exit(1);
	}

	const run = () => {
		const res = shorFactor(N, tries, { verbose });
		if (!res) console.log(`Failed to factor N=${N}. Try smaller N or more tries.`);
		else console.log(`N=${N} = ${res[0]} * ${res[1]}`);
	};

	if (seed !== undefined && Number.isFinite(seed)) withSeededRandom(seed, run);
	else run();
}

// run if direct (ESM-safe: process.argv[1] vs import.meta.url)
const entry = process.argv[1];
if (entry && import.meta.url === pathToFileURL(entry).href) {
	main().catch((err: unknown) => {
		console.error('Fatal error:', err instanceof Error ? err.message : err);
		process.exit(1);
	});
}
