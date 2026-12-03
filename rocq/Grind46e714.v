Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 658). *)
Lemma NUM78X1166 : 331964354 = 2 * 165982176 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
