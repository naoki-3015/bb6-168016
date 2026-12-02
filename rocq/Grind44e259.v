Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 331). *)
Lemma NUM76X1012 : 45301646 = 2 * 22650821 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
