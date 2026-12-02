Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 100). *)
Lemma NUM76X1156 : 7334756709 = S 7334756708.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
