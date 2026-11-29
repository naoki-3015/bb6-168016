Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 60). *)
Lemma NUM70X142 : 270729284 = 270729286 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
