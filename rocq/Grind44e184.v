Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 264). *)
Lemma NUM76X474 : 128253890 = 128253892 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
