(* ================================================================= *)
(* Phase 65 (companion): the factored closed identities of the     *)
(* nineteenth descent's tail (front offsets S65f1-f3, the TOP18     *)
(* S-identities in (V - 1) form, the band floor NUM65k, and the    *)
(* closing bridges NUM65m / NUM65n), each proved by div/mod        *)
(* decomposition at k = 2^20 from the Grind33c* components.        *)
(* DEVIATION (wrap-up fix): NUM65b / NUM65e' / NUM65f' / NUM65i' / *)
(* NUM65j' are stated in ATOM form (S applied to the predecessor   *)
(* literal) instead of (V - 1) form: at >= 3*10^9 the kernel       *)
(* conversion atom = S (atom - 1) forces unary evaluation of the   *)
(* subtraction and OOMs (Grind33n/o/p failed to compile), while the *)
(* atom form keeps every conversion syntactic.  NUM65b / NUM65e'   *)
(* are proved by symmetry + reflexivity (the S-literal = literal   *)
(* direction converts cheaply for their values; the literal =      *)
(* S-literal direction does not), NUM65f' / NUM65i' / NUM65j' by   *)
(* the div/mod route with the Z components below (reflexivity-    *)
(* and f_equal-based proofs explode for their values).             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind33c1 Grind33c2 Grind33c3 Grind33c4 Grind33c5 Grind33c6 Grind33c7 Grind33c8 Grind33c9 Grind33c10 Grind33c11 Grind33c12 Grind33c13 Grind33c14.

Lemma S65f1 : 2439552175 = (2439552176 - 1).
Proof.
  rewrite (Nat.div_mod_eq (2439552175) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((2439552176 - 1)) 1048576) at 1.
  rewrite D65f1X, M65f1X, D65f1Y, M65f1Y. reflexivity.
Qed.

Lemma S65f2 : 2439552175 = S (S (S 2439552172)).
Proof.
  rewrite (Nat.div_mod_eq (2439552175) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 2439552172))) 1048576) at 1.
  rewrite D65f2X, M65f2X, D65f2Y, M65f2Y. reflexivity.
Qed.

Lemma S65f3 : 2439552176 = S (S (S (S 2439552172))).
Proof.
  rewrite (Nat.div_mod_eq (2439552176) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 2439552172)))) 1048576) at 1.
  rewrite D65f3X, M65f3X, D65f3Y, M65f3Y. reflexivity.
Qed.

Lemma NUM65h : 4879104350 = (4879104351 - 1).
Proof.
  rewrite (Nat.div_mod_eq (4879104350) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((4879104351 - 1)) 1048576) at 1.
  rewrite D65hX, M65hX, D65hY, M65hY. reflexivity.
Qed.

(* Z components: div/mod of the ATOM forms S 3482565560 (= 3482565561), *)
(* S (S 4879104350) (= 4879104352) and S 4879104349 (= 4879104350),       *)
(* certified by the same evaluation-free Horner/nia pattern as the      *)
(* Grind33c* components.                                                *)
Lemma E65bZ : S 3482565560 = 1048576 * 3321 + 244665.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65bZ : 244665 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65bZ : (S 3482565560) / 1048576 = 3321.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65bZ E65bZ). Qed.

Lemma M65bZ : (S 3482565560) mod 1048576 = 244665.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65bZ E65bZ). Qed.

Lemma E65fpZ : S (S 4879104350) = 1048576 * 4653 + 80224.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65fpZ : 80224 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65fpZ : (S (S 4879104350)) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65fpZ E65fpZ). Qed.

Lemma M65fpZ : (S (S 4879104350)) mod 1048576 = 80224.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65fpZ E65fpZ). Qed.

Lemma E65iZ : S 4879104349 = 1048576 * 4653 + 80222.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65iZ : 80222 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65iZ : (S 4879104349) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65iZ E65iZ). Qed.

Lemma M65iZ : (S 4879104349) mod 1048576 = 80222.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65iZ E65iZ). Qed.

Lemma NUM65b : 3482565561 = S 3482565560.
Proof. symmetry. reflexivity. Qed.

Lemma NUM65e' : 4879104351 = S 4879104350.
Proof. symmetry. reflexivity. Qed.

Lemma NUM65f' : 4879104352 = S (S 4879104350).
Proof.
  rewrite (Nat.div_mod_eq (4879104352) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 4879104350)) 1048576) at 1.
  rewrite D65fpX, M65fpX, D65fpZ, M65fpZ. reflexivity.
Qed.

Lemma NUM65g : 3482565562 = S 3482565561.
Proof.
  rewrite (Nat.div_mod_eq (3482565562) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 3482565561) 1048576) at 1.
  rewrite D65gX, M65gX, D65gY, M65gY. reflexivity.
Qed.

Lemma NUM65i' : 4879104350 = S 4879104349.
Proof.
  rewrite (Nat.div_mod_eq (4879104350) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 4879104349) 1048576) at 1.
  rewrite D65iX, M65iX, D65iZ, M65iZ. reflexivity.
Qed.

Lemma E65jZ : S (S 4879104349) = 1048576 * 4653 + 80223.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65jZ : 80223 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65jZ : (S (S 4879104349)) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65jZ E65jZ). Qed.

Lemma M65jZ : (S (S 4879104349)) mod 1048576 = 80223.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65jZ E65jZ). Qed.

Lemma NUM65j' : 4879104351 = S (S 4879104349).
Proof.
  rewrite (Nat.div_mod_eq (4879104351) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 4879104349)) 1048576) at 1.
  rewrite D65jX, M65jX, D65jZ, M65jZ. reflexivity.
Qed.

Lemma NUM65k : 4879104350 = (4879104351 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (4879104350) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((4879104351 + 2) - 3) 1048576) at 1.
  rewrite D65kX, M65kX, D65kY, M65kY. reflexivity.
Qed.

Lemma NUM65m : 4879104354 = S (4879104351 + 2).
Proof.
  rewrite (Nat.div_mod_eq (4879104354) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (4879104351 + 2)) 1048576) at 1.
  rewrite D65mX, M65mX, D65mY, M65mY. reflexivity.
Qed.

Lemma NUM65n : 4879104352 = S 4879104351.
Proof.
  rewrite (Nat.div_mod_eq (4879104352) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 4879104351) 1048576) at 1.
  rewrite D65nX, M65nX, D65nY, M65nY. reflexivity.
Qed.

Lemma NUM65m2 : 2439552176 = S 2439552175.
Proof.
  rewrite (Nat.div_mod_eq (2439552176) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 2439552175) 1048576) at 1.
  rewrite D65m2X, M65m2X, D65m2Y, M65m2Y. reflexivity.
Qed.

