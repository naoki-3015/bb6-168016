Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 210). *)
Lemma NUM76X1011 : 263834773 = 263834775 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
