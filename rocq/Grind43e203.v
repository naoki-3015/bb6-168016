Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 281). *)
Lemma NUM75X592 : 286888695 = 286888697 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
