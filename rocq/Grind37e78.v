Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 169). *)
Lemma NUM69X746 : 50857618 = S 50857617.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
