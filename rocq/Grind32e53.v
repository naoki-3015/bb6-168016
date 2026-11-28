Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 57). *)
Lemma NUM64X151 : 53337164 = 53337166 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
