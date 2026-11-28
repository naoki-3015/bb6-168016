(* ================================================================= *)
(* Phase 65 (companion): NUM65a, 4879104350 = 2 * 2439552173 + 4, the             *)
(* hGRIND_even bridge of the TOP18 closings, by div/mod            *)
(* decomposition (the NUM60a pattern).  The sum side is            *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each      *)
(* summand separately, and the parts are recombined with           *)
(* variable-only ring lemmas plus one small eqb step.              *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind33c15.

Lemma E65aS : 2439552173 = 1048576 * 2326 + 564397.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT65aS : 564397 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D65aS : 2439552173 / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65aS E65aS). Qed.
Lemma M65aS : 2439552173 mod 1048576 = 564397.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65aS E65aS). Qed.

Lemma R65a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R65a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R65a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E65a : 564397 + 564397 + 4 = 1048576 + 80222.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM65a : 4879104350 = 2 * 2439552173 + 4.
Proof.
  rewrite (Nat.div_mod_eq 4879104350 1048576) at 1.
  rewrite D65aX, M65aX.
  rewrite R65a0.
  rewrite (Nat.div_mod_eq 2439552173 1048576).
  rewrite D65aS, M65aS.
  rewrite R65a1.
  rewrite E65a.
  rewrite R65a2.
  reflexivity.
Qed.
