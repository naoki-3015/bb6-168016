Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 55). *)
Lemma NUM64X145 : 53337168 = 53337170 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
