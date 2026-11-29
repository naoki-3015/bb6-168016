Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 57). *)
Lemma NUM70X42 : 291502590 = 2 * 10386650 + 270729290.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
