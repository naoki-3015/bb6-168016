Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 289). *)
Lemma NUM76X635 : 109889500 = 109889502 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
