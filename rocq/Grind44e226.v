Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 301). *)
Lemma NUM76X335 : 88507370 = 88507372 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
