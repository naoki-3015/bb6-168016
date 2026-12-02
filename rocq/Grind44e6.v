Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 103). *)
Lemma NUM76X1148 : 7334756708 = S 7334756707.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
