Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 58). *)
Lemma NUM64X152 : 53337164 = 2 * 6981618 + 39373928.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
