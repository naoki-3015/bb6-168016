Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 484). *)
Lemma NUM78X2671 : 914111608 = 2 * 172563566 + 568984476.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
