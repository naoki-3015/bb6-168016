Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 138). *)
Lemma NUM76X852 : 1600388723 = 2 * 648181830 + 304025063.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
