Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 168). *)
Lemma NUM69X744 : 50857618 = 2 * 25428807 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
