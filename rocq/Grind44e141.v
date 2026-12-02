Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 225). *)
Lemma NUM76X35 : 182364130 = 182364132 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
