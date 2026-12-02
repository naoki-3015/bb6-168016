Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 298). *)
Lemma NUM76X330 : 88507372 = 88507374 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
