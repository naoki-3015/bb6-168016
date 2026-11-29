Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 49). *)
Lemma NUM70X20 : 301153388 = S 301153387.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
