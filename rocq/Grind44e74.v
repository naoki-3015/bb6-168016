Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 165). *)
Lemma NUM76X462 : 657479633 = 2 * 256674756 + 144130121.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
