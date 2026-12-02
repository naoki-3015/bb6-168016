Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 337). *)
Lemma NUM76X808 : 42614558 = 42614560 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
