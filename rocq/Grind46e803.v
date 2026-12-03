Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 738). *)
Lemma NUM78X2290 : 228890630 = 228890632 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
