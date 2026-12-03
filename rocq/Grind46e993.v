Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 909). *)
Lemma NUM78X3274 : 87588086 = 87588088 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
