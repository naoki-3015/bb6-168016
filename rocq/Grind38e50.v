Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 54). *)
Lemma NUM70X35 : 291502594 = 291502596 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
