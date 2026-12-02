Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 334). *)
Lemma NUM76X803 : 42614560 = 42614562 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
