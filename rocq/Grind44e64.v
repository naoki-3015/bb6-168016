Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 156). *)
Lemma NUM76X1137 : 738785132 = S 738785131.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
