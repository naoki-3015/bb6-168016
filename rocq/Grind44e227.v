Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 302). *)
Lemma NUM76X336 : 88507368 = 88507370 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
