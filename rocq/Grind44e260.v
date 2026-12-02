Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 332). *)
Lemma NUM76X1014 : 45301646 = S 45301645.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
