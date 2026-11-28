Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 51). *)
Lemma NUM64X375 : 56957929 = 56957931 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
