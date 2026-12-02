Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 211). *)
Lemma NUM76X1016 : 263834771 = 263834773 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
