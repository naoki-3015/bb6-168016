Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 253). *)
Lemma NUM76X816 : 144130119 = 144130121 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
