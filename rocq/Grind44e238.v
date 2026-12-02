Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 312). *)
Lemma NUM76X383 : 84803870 = S 84803869.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
