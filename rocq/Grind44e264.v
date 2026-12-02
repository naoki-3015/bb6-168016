Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 336). *)
Lemma NUM76X812 : 42614560 = S 42614559.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
