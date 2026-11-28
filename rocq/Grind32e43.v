Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 48). *)
Lemma NUM64X109 : 59922982 = 2 * 3292906 + 53337170.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
