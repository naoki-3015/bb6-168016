Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 201). *)
Lemma NUM76X1139 : 304025057 = 304025059 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
