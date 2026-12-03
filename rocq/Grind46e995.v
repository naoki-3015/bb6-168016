Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 910). *)
Lemma NUM78X3275 : 87588086 = 2 * 20407274 + 46773538.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
