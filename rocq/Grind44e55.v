Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 148). *)
Lemma NUM76X447 : 896198673 = 896198675 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
