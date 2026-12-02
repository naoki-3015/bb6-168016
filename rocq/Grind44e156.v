Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 239). *)
Lemma NUM76X122 : 170379588 = 170379590 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
