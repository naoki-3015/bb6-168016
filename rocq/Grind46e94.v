Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1082). *)
Lemma NUM78X4447 : 41552366 = 41552367 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
