Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 299). *)
Lemma NUM76X338 : 88507372 = 2 * 44253683 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
