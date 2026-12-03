Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 475). *)
Lemma NUM78X3367 : 975036717 = 975036719 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
