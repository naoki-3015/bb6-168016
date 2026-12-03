Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 776). *)
Lemma NUM78X2012 : 186910816 = 186910818 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
