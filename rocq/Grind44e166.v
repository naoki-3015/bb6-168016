Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 248). *)
Lemma NUM76X171 : 153512506 = 153512508 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
