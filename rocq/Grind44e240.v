Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 314). *)
Lemma NUM76X1125 : 53365157 = S 53365156.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
