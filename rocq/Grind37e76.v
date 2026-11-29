Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 167). *)
Lemma NUM69X742 : 50857618 = 50857619 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
