Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 143). *)
Lemma NUM74X665 : 564155994 = 564155996 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
