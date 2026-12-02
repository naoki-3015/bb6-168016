Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 235). *)
Lemma NUM76X1126 : 173231473 = 173231475 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
