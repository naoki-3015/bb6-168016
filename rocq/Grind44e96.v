Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 185). *)
Lemma NUM76X25 : 363295462 = 363295463 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
