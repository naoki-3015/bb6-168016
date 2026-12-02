Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 101). *)
Lemma NUM76X1144 : 7334756708 = 7334756709 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
