Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 44). *)
Lemma NUM64X65 : 63215888 = 2 * 1646450 + 59922988.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
