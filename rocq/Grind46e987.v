Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 903). *)
Lemma NUM78X750 : 95402470 = 2 * 47701234 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
