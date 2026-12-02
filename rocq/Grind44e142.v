Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 226). *)
Lemma NUM76X36 : 182364128 = 182364130 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
