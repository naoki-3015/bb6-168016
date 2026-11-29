Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 89). *)
Lemma NUM69X758 : 269867176 = S 269867175.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
