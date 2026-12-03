Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 932). *)
Lemma NUM78X1715 : 80498264 = 80498266 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
