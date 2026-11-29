Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 88). *)
Lemma NUM70X371 : 42618613 = S 42618612.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
