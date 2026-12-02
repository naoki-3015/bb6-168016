Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 303). *)
Lemma NUM76X337 : 88507368 = 2 * 44253683 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
